Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 428). *)
Lemma NUM78X1213 : 1343986292 = 2 * 488802472 + 366381348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
