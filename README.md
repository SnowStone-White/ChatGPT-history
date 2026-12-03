# 夜读笔记 · ChatGPT-history

网站导览、页面设计、技术栈和发布说明以 HTML 笔记存放在 `notes/网站说明/`，可从档案的「网站说明」分类浏览。[在线说明](https://snowstone-white.github.io/ChatGPT-history/archive.html?dir=%E7%BD%91%E7%AB%99%E8%AF%B4%E6%98%8E) · [HTML 笔记源码](notes/%E7%BD%91%E7%AB%99%E8%AF%B4%E6%98%8E/)

把 Markdown、HTML 笔记和附件放在 `notes/分类名/`。首页展示最近更新和分类入口，档案页支持按目录、子目录和文件类型浏览。Markdown 阅读页支持目录、表格、代码块、公式及相对链接。HTML 阅读页提供网站主题和原始网页入口。原有分类目录继续显示，仓库根目录中的旧笔记归入「未分类」。

```text
notes/
  论文笔记/
    示例.md
    图表/
      图一.png
```

笔记合并到 `main` 后，GitHub Actions 会构建并部署 Pages。新版清单在线可访问后，工作流通过 Firebase 通知已打开的首页和档案页。目录浏览、搜索和筛选使用浏览器里的清单。首次打开、切回页面以及前台定期检查 Pages 上的版本，作为推送的补充。

部署管理服务后，档案页的「管理笔记」支持 GitHub 登录、分类上传、Markdown 编辑和单文件删除。接入步骤见[管理服务说明](admin/README.md)。

## 首次配置

1. 在 GitHub 仓库 **Settings → Pages → Build and deployment** 中，将 **Source** 设为 **GitHub Actions**。先验证构建，再切换现有站点的发布源。
2. 在 Firebase 创建项目和 **Web 应用**，创建锁定模式的 **Realtime Database**。从应用设置复制 Web SDK 配置，保存为 JSON，并确保其中包含 Realtime Database 控制台给出的 `databaseURL`。
3. 在 **Firebase → Authentication → Sign-in method** 启用 **Email/Password**。在 **Users** 添加专用发布账号，记录账号邮箱、密码和 UID。在 **Realtime Database → Rules** 粘贴 [数据库规则](firebase/database.rules.json)，将 `REPLACE_WITH_FIREBASE_PUBLISHER_UID` 替换为账号 UID，再发布规则。访客可匿名订阅 `/releases/latest`，发布账号有该路径的写入权限。
4. 在 GitHub 仓库 **Settings → Secrets and variables → Actions** 填入下表中的变量和 Secret。第一次填写或更新配置后，可以在 **Actions → Build and publish notes → Run workflow** 选择 `main` 手动发布。

| 名称 | 类型 | 内容 |
| --- | --- | --- |
| `FIREBASE_WEB_CONFIG` | Repository variable | 含 `databaseURL` 的 Firebase Web SDK 配置 JSON |
| `FIREBASE_PUBLISHER_EMAIL` | Repository variable | 发布账号邮箱 |
| `FIREBASE_PUBLISHER_PASSWORD` | Repository secret | 发布账号密码 |

Firebase 推送配置尚未完成时，站点通过 Pages 版本检查同步。若 Actions 显示 Firebase 通知失败，部署状态和通知状态分别显示在运行摘要中。

## 保密笔记

首页和档案右上角的「站主登录」会打开登录页。通过身份校验后，页头显示登录状态和「退出登录」。保密文件和附件保存在独立私有仓库的 `notes/分类名/`。私库工作流分别向 Cloudflare 和 Firebase 发布。

### Cloudflare 权限校验

页面由 GitHub Pages 提供。站主首次用邮箱和 43 位初始登录码登录，然后展开「修改 Cloudflare 登录密码」，设置 15–128 个字符的新密码。保存后初始登录码失效，其他设备需用新密码登录。Cloudflare Pages Functions 每次读取都检查站主会话，并限制短时间内的重复登录尝试。D1 保存密码校验值和可撤销的会话，KV 保存渲染后的笔记和原文件。GitHub Pages 的浏览器会话保存于当前标签页，有效期一小时。[Firebase 备用登录](https://snowstone-white.github.io/ChatGPT-history/private.html?auth=firebase)

1. 在 Cloudflare 建立 Pages 项目、名称为 `<项目名>-auth` 的 D1 数据库和用于保密笔记的 KV 命名空间。运行 `node tools/cloudflare-config.mjs` 生成仓库根目录的 Wrangler 配置，并用 `wrangler d1 execute PRIVATE_DB --remote --file cloudflare/schema.sql` 初始化 D1。
2. 通过 Pages Secrets 设置 `PRIVATE_OWNER_EMAIL`、`PRIVATE_OWNER_DIGEST`、`PRIVATE_OWNER_PASSWORD_PEPPER` 和 `PRIVATE_PUBLISH_DIGEST`。初始登录码和私库发布密钥分别用 `randomBytes(32).toString("base64url")` 生成，对应摘要是密钥原文的 SHA-256 十六进制值。密码校验密钥单独用 `randomBytes(32).toString("hex")` 生成。站主保管初始登录码，私库的 Actions Secret 保管发布密钥。
3. 构建时设置 `NOTES_CLOUDFLARE_BUILD=api`，运行 `node tools/build-site.mjs`，用 Wrangler 发布 `dist-cloudflare`。旧 Cloudflare 页面地址会转至原 GitHub Pages。公开仓库配置下表的变量和部署密钥后，主分支提交会触发 API 的自动部署。
4. 在私有仓库设置 `CLOUDFLARE_PRIVATE_URL` 和 `CLOUDFLARE_PRIVATE_PUBLISH_KEY` 并运行私库发布。在公开仓库设置 `NOTES_CLOUDFLARE_API_URL` 后发布 GitHub Pages，从原站验证登录、读取、下载及退出。

已有部署启用改密前，先将 `cloudflare/schema.sql` 中的新增表和索引应用至 D1，并添加 `PRIVATE_OWNER_PASSWORD_PEPPER`。若忘记自设密码，可以先使用 Firebase 备用入口。要恢复 Cloudflare 初始登录码，在 D1 管理控制台清除 `owner_password` 中的校验值和 `owner_sessions` 中的会话，再用初始登录码登录并设置新密码。

| 类型 | 名称 | 值 |
| --- | --- | --- |
| Variable | `CLOUDFLARE_ACCOUNT_ID` | Cloudflare 账号 ID |
| Variable | `CLOUDFLARE_PAGES_PROJECT` | Pages 项目名 |
| Variable | `CLOUDFLARE_PRIVATE_D1_ID` | D1 数据库 ID |
| Variable | `CLOUDFLARE_PRIVATE_KV_ID` | KV 命名空间 ID |
| Variable | `NOTES_CLOUDFLARE_API_URL` | 已验证可用的 `https://<项目>.pages.dev` API 根地址 |
| Secret | `CLOUDFLARE_PAGES_DEPLOY_TOKEN` | 有该 Cloudflare 账号 Pages 编辑权限的 API Token |

### Firebase 备用入口

私库工作流将保密内容发布到 Firebase 的 `privateLibrary` 节点。Firebase 会检查目录、正文和原文件的每一次读取。

首次配置需要在 Firebase Authentication 创建两个不同的邮箱密码账号，分别供站主阅读和私库发布。在 Firebase 当前的数据库规则里加入 [规则模板](firebase/database.rules.json) 中的 `privateLibrary` 部分，替换 `REPLACE_WITH_PRIVATE_OWNER_UID` 和 `REPLACE_WITH_PRIVATE_PUBLISHER_UID`。保留现有 `releases` 规则和默认拒绝设置。发布账号的凭据只存放在私库的 Actions 配置中。

## 本地预览

使用 Node.js 24 和 npm 构建。以下命令用 Python 的静态服务器预览构建产物。

```bash
npm ci
npm run build
python -m http.server --directory dist 8000
```

打开 [http://localhost:8000](http://localhost:8000) 查看首页和阅读页。
