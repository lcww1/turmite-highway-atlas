import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨259,726,8,9⟩,0xfcfefefcf8fc7e0f07,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 4624621752
def period : Nat := 284

def a0 : Packed := ⟨(260,726),.north,0x101020201000000010807070000000002070300000000000208050d00000000010900080e00000000000a030b0f00000000000b050d⟩
def a64 : Packed := ⟨(262,730),.south,0x101010101010000010403030402000001030f0e0800000001030e0a00000000010409060e00000001020900090f00000000000a030c1000000000000b060e⟩
def a128 : Packed := ⟨(264,730),.north,0x1010202010100000108070708020000020713130c0000000207140d0000000001090f070e00000001020a01090f00000000000a030c1000000000000b060e⟩
def a192 : Packed := ⟨(266,734),.north,0x10302020201010001030f0d0708020001030e1a130c0000010409160e000000010209110a0f00000001020b030b1000000000000a050e1000000000000c070e⟩
def a256 : Packed := ⟨(262,732),.south,0x1010202010100000108070607020100020713110a0802000207131c130c000001080d160e000000010209110a0f00000001020b030b1000000000000a050e1000000000000c070e⟩
def a284 : Packed := ⟨(262,728),.north,0x1010202010100000108070708020100020713130c0802000208151d130c0000010910180e00000001020a130b0f00000001020b050d1000000000000c070e1000000000000c070e⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLLLRRR.blank_if_entry
