Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 415). *)
Lemma NUM78X1636 : 1412820268 = 2 * 706410130 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
