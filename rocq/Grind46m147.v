Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u5044 : 1 <= 112903773.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
