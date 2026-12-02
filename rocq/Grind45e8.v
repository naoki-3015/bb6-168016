Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 16). *)
Lemma NUM77X31 : 2175495958960 = S 2175495958959.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
