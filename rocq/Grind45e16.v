Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 23). *)
Lemma NUM77X22 : 215795944656 = 2 * 107897972325 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
