Require Import Arith Lia.
Require Import Grind39h.
Lemma P71s750 : 210033642 <= 221248227.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
