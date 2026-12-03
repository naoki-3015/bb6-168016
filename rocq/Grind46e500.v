Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 465). *)
Lemma NUM78X2300 : 1042845931 = S 1042845930.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
