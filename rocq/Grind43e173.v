Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 254). *)
Lemma NUM75X1614 : 399672007 = 2 * 75969821 + 247732365.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
