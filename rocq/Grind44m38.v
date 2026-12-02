Require Import Arith Lia.
Require Import Grind44h.
Lemma P76u5729 : 1 <= 256674757.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
