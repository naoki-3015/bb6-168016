Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 365). *)
Lemma NUM75X773 : 141004325 = 2 * 527502 + 139949321.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
