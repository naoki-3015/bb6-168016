Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 549). *)
Lemma NUM78X1462 : 704913117 = 2 * 129539659 + 445833799.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
