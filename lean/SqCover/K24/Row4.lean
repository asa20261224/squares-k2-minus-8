import SqCheck.Data24
namespace SqCover
set_option maxHeartbeats 0 in
theorem row24_4 : checkRow T24 noSkip 200 4 = true := by native_decide
end SqCover
