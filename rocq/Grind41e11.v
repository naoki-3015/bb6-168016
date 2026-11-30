Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 19). *)
Lemma NUM73X6 : 22294047518 = 2 * 11147023756 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
