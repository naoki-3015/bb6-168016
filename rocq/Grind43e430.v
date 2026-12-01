Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 486). *)
Lemma NUM75X2227 : 60219414 = 60219416 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
