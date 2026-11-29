Require Import Arith Lia.
Require Import Grind38h.
Lemma P70u3220 : 1 <= 2999815990.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
