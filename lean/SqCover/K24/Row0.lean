import SqCheck.Data24
namespace SqCover
set_option maxHeartbeats 0 in
theorem row24_0 : checkRow T24 noSkip 200 0 = true := by native_decide
end SqCover
