Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 2). *)
Lemma NUM79X3 : 53051626465210 = 53051626465212 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
