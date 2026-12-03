Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1059). *)
Lemma NUM78X3687 : 48945608 = 48945610 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
