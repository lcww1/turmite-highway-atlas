import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLLLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-333,229,10,12⟩,0xfc3f3fcff7fffffffff7f8fc3e0f0,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 287757810
def period : Nat := 228

def a0 : Packed := ⟨(-327,229),.north,0x1010101000000000001030504010000000201040707040100000306070a0a0502010000040a0f0e0803010000000c01020b04010000000000050d05010000000000000008020100000000000000060401000000000000000604010000000000⟩
def a64 : Packed := ⟨(-329,235),.south,0x1010101000000000001030504010000000001040707040100000202060a0a050201000306080d0d0703010000040a10100a04010000000c02030c05010000000000060e05010000000000000009030100000000000000070501000000000000000705010000000000⟩
def a128 : Packed := ⟨(-331,239),.north,0x1010101000000000001020404010000000001030607040100000001040708050201000303060a0a0603010004090b0f0f0904010000060d13130c05010000000d04050d05010000000000070f05010000000000000009030100000000000000070501000000000000000705010000000000⟩
def a192 : Packed := ⟨(-327,233),.north,0x1010101000000000001030504010000020201040707040100000306070a0a0502010003040a0f0e0803010004090c11120b04010000060d14150d05010000000d04050f07010000000000070f07040100000000000009030201000000000000070501000000000000000705010000000000⟩
def a228 : Packed := ⟨(-329,231),.north,0x1010101000000000001030504010000020201040707040100000306070a0a0502010003040a0f0e0803010004090c11120b04010000060d14150d05010000000d0405100802010000000007100806040100000000000a060604010000000000070705030100000000000705020100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLLLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLLLRLRLL.blank_if_entry
