Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u31100 : 1 <= 84903961.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
