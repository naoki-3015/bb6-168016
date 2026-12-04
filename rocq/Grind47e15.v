Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 3). *)
Lemma NUM79X4 : 53051626465210 = 2 * 10106216237375 + 32839193990460.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
