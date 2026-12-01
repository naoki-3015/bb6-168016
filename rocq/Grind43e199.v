Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 278). *)
Lemma NUM75X58 : 297937660 = 2 * 148968828 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
