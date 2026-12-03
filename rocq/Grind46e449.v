Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 419). *)
Lemma NUM78X1635 : 1412820263 = 2 * 706410130 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
