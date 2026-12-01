Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u5333 : 1 <= 141891213.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
