Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 707). *)
Lemma NUM78X3928 : 265897867 = 2 * 13530434 + 238836999.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
