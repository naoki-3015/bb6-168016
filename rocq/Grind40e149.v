Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 232). *)
Lemma NUM72X1272 : 60732780 = S 60732779.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
