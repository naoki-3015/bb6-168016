Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 516). *)
Lemma NUM75X1046 : 49600674 = 49600675 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
