Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 518). *)
Lemma NUM75X1050 : 49600674 = S 49600673.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
