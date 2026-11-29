Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 70). *)
Lemma NUM70X378 : 145219796 = S 145219795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
