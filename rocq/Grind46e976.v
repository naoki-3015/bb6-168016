Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 894). *)
Lemma NUM78X698 : 95536286 = 2 * 47768141 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
