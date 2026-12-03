Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 427). *)
Lemma NUM78X1212 : 1343986292 = 1343986294 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
