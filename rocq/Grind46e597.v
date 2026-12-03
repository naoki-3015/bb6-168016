Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 552). *)
Lemma NUM78X3088 : 701175530 = S 701175529.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
