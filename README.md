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

首页和档案右上角的「站主登录」会打开登录页。通过身份校验后，首页、档案和保密阅读页的页头会显示当前标签页的登录状态，并提供「退出登录」。保密文件和附件保存在独立私有仓库的 `notes/分类名/`，其工作流将内容发布到 Firebase 的 `privateLibrary` 节点。Firebase 会检查目录、正文和原文件的每一次读取。

首次配置需要在 Firebase Authentication 创建两个不同的邮箱密码账号，分别供站主阅读和私库发布。在 Firebase 当前的数据库规则里加入 [规则模板](firebase/database.rules.json) 中的 `privateLibrary` 部分，替换 `REPLACE_WITH_PRIVATE_OWNER_UID` 和 `REPLACE_WITH_PRIVATE_PUBLISHER_UID`。保留现有 `releases` 规则和默认拒绝设置。发布账号的凭据只存放在私库的 Actions 配置中。

## 本地预览

使用 Node.js 24 和 npm 构建。以下命令用 Python 的静态服务器预览构建产物。

```bash
npm ci
npm run build
python -m http.server --directory dist 8000
```

打开 [http://localhost:8000](http://localhost:8000) 查看首页和阅读页。
