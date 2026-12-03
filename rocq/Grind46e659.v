Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 608). *)
Lemma NUM78X2185 : 472222522 = S 472222521.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
