Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1044). *)
Lemma NUM78X14 : 53365153 = 53365155 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
