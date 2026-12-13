const apiPath = '/api/link';
const scriptPath = '/markets/aura-link-ui.js';

export const retiredAuraLinkRoutes = [apiPath, `${apiPath}/*`, scriptPath];

export function isRetiredAuraLinkPath(path) {
  return path === apiPath || path.startsWith(apiPath + '/') || path === scriptPath;
}
