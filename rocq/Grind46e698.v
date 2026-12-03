Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 643). *)
Lemma NUM78X1210 : 345650310 = S 345650309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
