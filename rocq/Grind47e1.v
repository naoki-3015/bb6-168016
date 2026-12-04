Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 1). *)
Lemma NUM79X2 : 53051626465212 = 53051626465214 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
