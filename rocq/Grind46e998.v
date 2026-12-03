Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 913). *)
Lemma NUM78X3556 : 87405320 = 87405322 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
