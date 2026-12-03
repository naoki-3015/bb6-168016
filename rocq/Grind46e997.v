Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 912). *)
Lemma NUM78X3555 : 87405322 = 87405324 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
