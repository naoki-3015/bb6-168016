Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 139). *)
Lemma NUM72X396 : 550461479 = S 550461478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
