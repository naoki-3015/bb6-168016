Require Import Arith Lia.
Require Import Grind40h.
Lemma P72u3044 : 1 <= 478167524.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
