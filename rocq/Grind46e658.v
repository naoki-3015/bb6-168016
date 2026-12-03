Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 607). *)
Lemma NUM78X1209 : 488802472 = S 488802471.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
