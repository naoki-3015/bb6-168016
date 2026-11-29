Require Import Arith Lia.
Require Import Grind38h.
Lemma P70u3204 : 1 <= 41981435.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
