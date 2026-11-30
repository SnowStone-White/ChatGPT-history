# 夜读笔记 · 保密档案

将保密 Markdown、HTML 和附件提交到此私有仓库的 `notes/分类名/`。可从 [夜读笔记站主登录](https://snowstone-white.github.io/ChatGPT-history/private.html) 阅读。相对路径可引用保密档案中的其他文件。

首次运行前，在本仓库的 Settings → Secrets and variables → Actions 配置以下项目。

| 类型 | 名称 | 值 |
| --- | --- | --- |
| Variable | `FIREBASE_WEB_CONFIG` | 与公开站使用的 Firebase Web 配置一致 |
| Variable | `FIREBASE_PRIVATE_PUBLISHER_EMAIL` | 私库发布账号邮箱 |
| Secret | `FIREBASE_PRIVATE_PUBLISHER_PASSWORD` | 私库发布账号密码 |

Firebase 数据库规则需指定站主账号 UID 和私库发布账号 UID。站主登录使用独立的阅读账号。将 `notes/` 中的文件提交到 `main` 后，Actions 会自动发布，也可以在 Actions 页面手动运行。
