Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u11236 : 1 <= 129539660.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
