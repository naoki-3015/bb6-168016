Require Import Arith Lia.
Require Import Grind40h.
Lemma P72u6533 : 1 <= 1295411149.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
