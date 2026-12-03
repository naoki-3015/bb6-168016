Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 973). *)
Lemma NUM78X4658 : 66004313 = S (S 66004311).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
