Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 132). *)
Lemma NUM76X422 : 1685617848 = 2 * 842808922 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
