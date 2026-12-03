Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 578). *)
Lemma NUM78X2757 : 568984474 = S 568984473.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
