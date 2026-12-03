Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1073). *)
Lemma NUM78X1150 : 47236176 = S 47236175.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
