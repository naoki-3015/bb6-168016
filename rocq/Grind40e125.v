Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 210). *)
Lemma NUM72X759 : 97572062 = 97572064 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
