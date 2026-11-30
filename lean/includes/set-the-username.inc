<pre class="highlight" data-language="lean">/-- `set the username` (`#set-the-username`). -/
def setUsername (url : URLRecord) (username : String) : URLRecord :=
  { url with username := utf8PercentEncodeString username inUserinfoEncodeSet }
</pre>
