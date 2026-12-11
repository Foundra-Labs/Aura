import { predictionRequestDraft } from './prediction-request.mjs';

const section = document.getElementById('request-prediction');
const details = section.querySelector('details');
const form = document.getElementById('prediction-request');
const status = document.getElementById('prediction-request-status');
const manual = document.getElementById('prediction-request-copy');
const draftText = document.getElementById('prediction-request-text');

function openLinkedForm() {
  if (window.location.hash === '#request-prediction') details.open = true;
}
window.addEventListener('hashchange', openLinkedForm);
openLinkedForm();
form.hidden = false;

form.addEventListener('submit', async event => {
  event.preventDefault();
  status.classList.remove('error');
  manual.hidden = true;
  try {
    const { body, mailto } = predictionRequestDraft(Object.fromEntries(new FormData(form)));
    draftText.value = body;
    manual.hidden = false;
    if (event.submitter?.value === 'copy') {
      try {
        await navigator.clipboard.writeText(body);
        status.textContent = 'Request copied. Email it to Foundra for review.';
      } catch {
        draftText.focus();
        draftText.select();
        status.textContent = 'Copy the selected draft and email it to Foundra.';
      }
    } else {
      status.textContent = 'Send the email draft to request review. If your email app does not open, copy the draft below.';
      window.location.href = mailto;
    }
  } catch (error) {
    status.classList.add('error');
    status.textContent = error.message;
  }
});
