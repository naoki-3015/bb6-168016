Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 20). *)
Lemma NUM73X5 : 22294047515 = 2 * 11147023756 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
