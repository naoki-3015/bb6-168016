Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 107). *)
Lemma NUM69X777 : 130744076 = S 130744075.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
