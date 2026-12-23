import SqCheck.Data24
namespace SqCover
set_option maxHeartbeats 0 in
theorem row24_9 : checkRow T24 noSkip 200 9 = true := by native_decide
end SqCover
