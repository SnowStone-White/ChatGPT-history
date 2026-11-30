# 笔记管理服务

管理页通过 GitHub App 登录。只有仓库所有者可以读取源文件、上传、编辑和删除。每项变更都会提交到 `main`，随后触发现有的 GitHub Pages 发布流程。

## 部署

1. 在自己的 Cloudflare 账户登录 Wrangler，从仓库根目录部署 Worker，并记录部署输出的 HTTPS 域名。

   ```bash
   npx wrangler@4 login
   npx wrangler@4 deploy --config admin/wrangler.jsonc
   ```

2. 在 GitHub 个人设置的 **Developer settings → GitHub Apps → New GitHub App** 创建只供本账户使用的应用。设置 Homepage URL 为 Worker 地址，Callback URL 为 `https://你的域名/auth/callback`，关闭 Webhook。仓库权限只需 **Contents → Read and write**，并将应用安装到 `SnowStone-White/ChatGPT-history`。
3. 在应用设置生成 Client Secret 和私钥。安装页面 URL 结尾的数字是安装 ID。通过 Cloudflare Worker 的 **Settings → Variables and Secrets** 配置下列值。请将凭据直接保存在 Worker Secrets。

| 名称 | 值 |
| --- | --- |
| `ADMIN_ORIGIN` | Worker 的 HTTPS origin，末尾去掉斜杠 |
| `GITHUB_APP_CLIENT_ID` | GitHub App 设置里的 Client ID |
| `GITHUB_APP_CLIENT_SECRET` | GitHub App 的 Client Secret，使用 Secret 类型 |
| `GITHUB_APP_PRIVATE_KEY` | 私钥的完整 PEM 文本，使用 Secret 类型 |
| `GITHUB_INSTALLATION_ID` | 应用在该仓库的安装 ID |
| `SESSION_SECRET` | 至少 32 字节的随机值，使用 Secret 类型 |

4. 打开 Worker 地址，用仓库所有者的账号登录并确认能看到笔记列表。在 GitHub 仓库的 **Settings → Secrets and variables → Actions → Variables** 写入 `NOTES_ADMIN_URL`，值为 Worker 地址。手动运行一次 `Build and publish notes`，档案页的「管理笔记」会链接到 Worker。

[Cloudflare 静态资源文档](https://developers.cloudflare.com/workers/static-assets/) · [GitHub App 设置文档](https://docs.github.com/en/apps/creating-github-apps/registering-a-github-app/registering-a-github-app)

## 管理笔记

- 上传时输入分类路径，例如 `论文笔记/模型检测`。笔记与配套附件可以一次提交。
- 现有 Markdown 支持源码编辑和预览。编辑和删除都会检查打开文件时的 Git 版本，检测到并发修改时提示重新读取。
- 删除确认需要输入文件名。删除只作用于所选文件，可从 Git 历史恢复。批量上传遇到同名文件会提示冲突，原文件继续保留。
- 管理地址未配置时，Pages 上的入口显示接入状态。可继续用 GitHub 提交日常笔记。

本地测试运行 `node --test admin/worker.test.mjs`。配置 Worker 前可用 `npx wrangler@4 dev --config admin/wrangler.jsonc` 查看登录页。
