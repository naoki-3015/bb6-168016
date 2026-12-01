Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 253). *)
Lemma NUM75X1613 : 399672007 = 399672009 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
