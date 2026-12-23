import SqCheck.Data24
namespace SqCover
set_option maxHeartbeats 0 in
theorem row24_12 : checkRow T24 noSkip 200 12 = true := by native_decide
end SqCover
