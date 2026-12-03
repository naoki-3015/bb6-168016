Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 984). *)
Lemma NUM78X2175 : 65244872 = 65244874 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
